import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.shadowing', 'scope.global'],
	description: 'An each item named like a global (alert) shadows it inside the block only; outside the block the name denotes the global function',
	kind: 'runtime',
	html: '<p>Alert1</p><p>Alert2</p><p>function</p>'
});
