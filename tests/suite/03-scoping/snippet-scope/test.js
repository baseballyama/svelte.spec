import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.snippet"],
	description: "Snippet parameters are visible only in the snippet body; the snippet name is visible in its own body",
	kind: 'runtime',
	html: "<span>2</span><span>1</span><span>0</span><p>undefined</p>"
});
