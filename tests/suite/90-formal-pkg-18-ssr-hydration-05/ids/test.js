import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.props-id', 'props.id.hydration'],
	description: "Each hydrated instance has the $props.id() of its instance on the server: nested and sibling instances, in elements and blocks, next to instances without $props.id(); an instance that only the client has gets a new one (hydrate only: compares with the values of the server render)",
	kind: 'runtime',
	modes: ['hydrate'],
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [
				['root', 's1'],
				['a', 's2'],
				['a1', 's3'],
				['a11', 's4'],
				['a2', 's5'],
				['none', null],
				['b', 's6'],
				['c', 's7'],
				['then', 's8'],
				['then1', 's9'],
				['server', 's10'],
				['last', 's11']
			],
			scripts: [
				['root', 's1'],
				['a', 's2'],
				['a1', 's3'],
				['a11', 's4'],
				['a2', 's5'],
				['none', null],
				['b', 's6'],
				['c', 's7'],
				['then', 's8'],
				['then1', 's9'],
				['client', 'new'],
				['last', 's11']
			],
			ran: [],
			warnings: [],
			dom: [
				{ el: 'p', old: 0, attrs: { id: 's1', title: 'client' }, kids: ['id-s1'] },
				{ el: 'i', old: 1, attrs: { id: 's2' }, kids: ['s2'] },
				{ el: 'i', old: 2, attrs: { id: 's3' }, kids: ['s3'] },
				{ el: 'i', old: 3, attrs: { id: 's4' }, kids: ['s4'] },
				{ el: 'i', old: 4, attrs: { id: 's5' }, kids: ['s5'] },
				{
					el: 'div',
					old: 5,
					attrs: {},
					kids: [
						{ el: 'i', old: 6, attrs: { id: 's6' }, kids: ['s6'] },
						{ el: 'i', old: 7, attrs: { id: 's7' }, kids: ['s7'] }
					]
				},
				{ el: 'i', old: 8, attrs: { id: 's8' }, kids: ['s8'] },
				{ el: 'i', old: 9, attrs: { id: 's9' }, kids: ['s9'] },
				{ el: 'i', old: 'new', attrs: { id: 'new' }, kids: ['new'] },
				{ el: 'i', old: 11, attrs: { id: 's11' }, kids: ['s11'] }
			],
			after: []
		})
});
