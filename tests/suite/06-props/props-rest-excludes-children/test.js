import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.rest.contents'],
	description: 'A destructured children prop is excluded from the rest object, whose own keys follow the props object (ported from runtime-runes/props-rest and rest-props-excludes-properties)',
	kind: 'runtime',
	html: 'Foo <ul><li>name</li><li>title</li></ul><p>true false</p>'
});
