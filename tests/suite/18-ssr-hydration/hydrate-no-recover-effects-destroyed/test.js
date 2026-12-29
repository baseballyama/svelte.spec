import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.recover-cleanup', 'api.hydrate.mismatch-no-recover', 'api.hydrate.user-exception-no-recover'],
	description: "When hydration fails because of a mismatch or a user exception and recover is false, the effects of the failed attempt are destroyed before hydrate throws: the teardown function of its $effect.pre has run, and its $effect never runs (hydrate only: tests hydrate failures)",
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch'],
	test({ target, instance, assert, document, logs, flushSync }) {
		const { hydrate, unmount, Self } = instance.api;
		const html = target.innerHTML;
		// removes the instance that the harness hydrated, so that only the attempts below log
		unmount(instance);
		const i = html.lastIndexOf('</p>') + '</p>'.length;
		const trailing = html.slice(0, i) + '<i>x</i>' + html.slice(i);
		let failures = 0;
		const cases = [
			['mismatch', trailing, () => {}],
			['exception', html, () => {
				if (failures++ === 0) throw new Error('user boom');
			}]
		];
		for (const [label, content, fail] of cases) {
			const d = document.createElement('div');
			d.innerHTML = content;
			document.body.append(d);
			logs.length = 0;
			assert.throws(() => hydrate(Self, { target: d, props: { label, fail }, recover: false }));
			assert.deepEqual(logs, [`${label} pre`, `${label} pre teardown`]);
			flushSync();
			// the $effect of the attempt never runs
			assert.deepEqual(logs, [`${label} pre`, `${label} pre teardown`]);
			d.remove();
		}
	}
});
