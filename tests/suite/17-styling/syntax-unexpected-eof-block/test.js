import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.unexpected-eof"],
	description: "A block that is not closed before </style> is rejected with unexpected_eof",
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
