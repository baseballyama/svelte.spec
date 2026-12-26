<script>
	import { render } from 'svelte/server';
	import Default from './Default.svelte';
	import DefaultUnbound from './DefaultUnbound.svelte';
	import DefaultOfPattern from './DefaultOfPattern.svelte';
	import NestedObject from './NestedObject.svelte';
	import NestedDefault from './NestedDefault.svelte';
	import NestedNull from './NestedNull.svelte';
	import Element from './Element.svelte';
	import ComputedKey from './ComputedKey.svelte';
	import RestAfterKey from './RestAfterKey.svelte';
	import DefaultGiven from './DefaultGiven.svelte';
	import DefaultOfPatternGiven from './DefaultOfPatternGiven.svelte';
	import NestedObjectGiven from './NestedObjectGiven.svelte';
	import NestedDefaultGiven from './NestedDefaultGiven.svelte';
	import ElementGiven from './ElementGiven.svelte';

	function run(component) {
		try {
			return render(component).body;
		} catch (e) {
			return e.name;
		}
	}
</script>

<p>Default: {@html run(Default)}</p>
<p>DefaultUnbound: {@html run(DefaultUnbound)}</p>
<p>DefaultOfPattern: {@html run(DefaultOfPattern)}</p>
<p>NestedObject: {@html run(NestedObject)}</p>
<p>NestedDefault: {@html run(NestedDefault)}</p>
<p>NestedNull: {@html run(NestedNull)}</p>
<p>Element: {@html run(Element)}</p>
<p>ComputedKey: {@html run(ComputedKey)}</p>
<p>RestAfterKey: {@html run(RestAfterKey)}</p>
<p>DefaultGiven: {@html run(DefaultGiven)}</p>
<p>DefaultOfPatternGiven: {@html run(DefaultOfPatternGiven)}</p>
<p>NestedObjectGiven: {@html run(NestedObjectGiven)}</p>
<p>NestedDefaultGiven: {@html run(NestedDefaultGiven)}</p>
<p>ElementGiven: {@html run(ElementGiven)}</p>
