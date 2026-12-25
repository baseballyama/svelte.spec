import { defineTest } from '#harness';

export default defineTest({
	spec: ['render.call-apply-bind'],
	description: 'A callee that is an optional chain in parentheses is not a member expression, so the rule about call, apply and bind does not reject it',
	kind: 'compile'
});
