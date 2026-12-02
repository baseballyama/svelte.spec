import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.unused-exempt"],
	description: "from and to selectors in keyframes are not reported (ported from the reference test css/keyframes-from-to)",
	kind: 'compile',
	warnings: []
});
