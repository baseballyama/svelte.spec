import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.contract-nullish'],
	description: 'Evaluating a store subscription whose subscribe returns undefined throws a TypeError. Client mode only: what a component does after catching that error (the reference server renderer then fails while unsubscribing) is implementation-defined',
	modes: ['client'],
	kind: 'runtime',
	html: '<p>TypeError</p>'
});
