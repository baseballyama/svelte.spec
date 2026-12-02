import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.lang', 'ts.erase.annotations'],
	description: 'A type annotation on an each context followed by an index, and on a {@const} whose initializer is a string containing braces, is erased',
	kind: 'runtime',
	html: '<span>0: a {}</span><span>1: b {}</span>'
});
