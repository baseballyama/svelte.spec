import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.class-dynamic"],
	description: "The more-than-20 bail-out (PossibleAttributeValues step 2.e) is not reached when a chunk is combined with the previous one (step 2.b.ii continues with the next chunk): five concatenated two-way chunks (32 combinations) and a 21-way chunk after the text 'x ' keep known possible values, so .a and .zzz are reported as unused",
	kind: 'compile-warning',
	warnings: ["css_unused_selector", "css_unused_selector"]
});
