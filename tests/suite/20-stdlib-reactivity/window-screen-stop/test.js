import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.window.screen'],
	description: 'Once the last reader of screenLeft.current or screenTop.current is destroyed, the property is no longer read on later animation frames (polling stops), and a new reader starts polling again',
	kind: 'runtime',
	modes: ['client'],

	async test({ module: m, assert, window, flushSync, raf }) {
		for (const name of ['screenLeft', 'screenTop']) {
			const original = Object.getOwnPropertyDescriptor(window, name);
			let value = 0;
			let reads = 0;
			Object.defineProperty(window, name, {
				configurable: true,
				get() {
					reads++;
					return value;
				},
				set(v) {
					value = v;
				}
			});
			try {
				const log = [];
				let t = raf.time;
				const stop = m.watch(log, () => m.w[name].current);
				flushSync();
				raf.tick((t += 16));
				raf.tick((t += 16));
				assert.ok(reads > 0, `${name} is polled`);
				stop();
				await new Promise((r) => setTimeout(r, 0));
				const after_stop = reads;
				value = 5;
				raf.tick((t += 16));
				raf.tick((t += 16));
				raf.tick((t += 16));
				assert.equal(reads, after_stop, `${name} is not polled after the last reader is gone`);
				assert.deepEqual(log, [0]);
				const stop2 = m.watch(log, () => m.w[name].current);
				flushSync();
				value = 6;
				raf.tick((t += 16));
				assert.deepEqual(log, [0, 5, 6]);
				stop2();
				await new Promise((r) => setTimeout(r, 0));
				raf.tick((t += 16));
			} finally {
				if (original) Object.defineProperty(window, name, original);
				else delete window[name];
			}
		}
	}
});
