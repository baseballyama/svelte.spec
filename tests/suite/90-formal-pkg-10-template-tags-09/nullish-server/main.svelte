<script>
	import { render } from 'svelte/server';
	import ObjectMissing from './ObjectMissing.svelte';
	import ObjectNull from './ObjectNull.svelte';
	import ArrayMissing from './ArrayMissing.svelte';
	import ArrayNull from './ArrayNull.svelte';
	import InnerDefault from './InnerDefault.svelte';
	import ObjectRest from './ObjectRest.svelte';
	import ArrayRest from './ArrayRest.svelte';
	import Nested from './Nested.svelte';
	import NestedNull from './NestedNull.svelte';
	import DefaultNull from './DefaultNull.svelte';
	import DefaultNotForNull from './DefaultNotForNull.svelte';
	import Number from './Number.svelte';
	import Default from './Default.svelte';
	import EmptyArray from './EmptyArray.svelte';

	function run(component) {
		try {
			return render(component).body;
		} catch (e) {
			return e.name;
		}
	}
</script>

<p>ObjectMissing: {@html run(ObjectMissing)}</p>
<p>ObjectNull: {@html run(ObjectNull)}</p>
<p>ArrayMissing: {@html run(ArrayMissing)}</p>
<p>ArrayNull: {@html run(ArrayNull)}</p>
<p>InnerDefault: {@html run(InnerDefault)}</p>
<p>ObjectRest: {@html run(ObjectRest)}</p>
<p>ArrayRest: {@html run(ArrayRest)}</p>
<p>Nested: {@html run(Nested)}</p>
<p>NestedNull: {@html run(NestedNull)}</p>
<p>DefaultNull: {@html run(DefaultNull)}</p>
<p>DefaultNotForNull: {@html run(DefaultNotForNull)}</p>
<p>Number: {@html run(Number)}</p>
<p>Default: {@html run(Default)}</p>
<p>EmptyArray: {@html run(EmptyArray)}</p>
