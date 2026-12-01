import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.snippets', 'component.props.children'],
	description: 'A snippet block that is a direct child of a component element is passed as a prop with the snippet name; the other content becomes the children snippet',
	kind: 'runtime',
	html: '<section><h1><i>H</i></h1> body <span></span><footer>end</footer><p></p></section>'
});
