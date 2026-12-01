import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.create.missing'],
	description: 'The getter returned by createContext throws missing_context when no ancestor (nor the component itself) has set the context',
	kind: 'runtime',
	runtimeError: 'missing_context'
});
