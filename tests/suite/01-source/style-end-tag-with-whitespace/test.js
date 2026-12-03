import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.style.end-tag-gt"],
	description: "White space, including line terminators, may appear between </style and >",
	kind: 'compile',
	warnings: []
});
