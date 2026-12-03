import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.boolean', 'attr.runtime.case', 'attr.server.spread'],
	description: 'Spread property names are ASCII-lowercased (and mapped through the alias table) on HTML elements: a false boolean in any case removes the attribute, a true one adds it',
	kind: 'runtime',
	html: '<button>click me</button> <input> <input> <input readonly="" title="t">'
});
