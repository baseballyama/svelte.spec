import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.constant'],
	description: 'Binding a renamed let: binding of a named-slot svelte:fragment with bind: is an assignment to a constant (variant of validator/binding-let, whose plain form is ported in 11-bindings/let-directive-binding)',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
