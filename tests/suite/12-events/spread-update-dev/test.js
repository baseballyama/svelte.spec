import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.spread.update","event.spread.this-and-arguments"],
	description: "Dev mode: replacing, removing and restoring a spread event handler",
	kind: 'runtime',
	compileOptions: { runes: true, dev: true },
	runtimeWarnings: [],
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync, window, instance }) {
		const p = target.querySelector('p');
		const fire = () => {
			p.dispatchEvent(new window.Event('ping'));
			p.click();
		};
		fire();
		instance.set({ onping: () => console.log('B'), onclick: () => console.log('click B') });
		flushSync();
		fire();
		instance.set({ onping: null });
		flushSync();
		fire();
		instance.set({});
		flushSync();
		fire();
		instance.set({ onping: () => console.log('C'), onclick: () => console.log('click C') });
		flushSync();
		fire();
		assert.deepEqual(logs, [['A', 'P', 1], 'click A', 'B', 'click B', 'C', 'click C']);
	}
});
