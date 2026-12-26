<script>
	import { render } from 'svelte/server';
	import Number from './Number.svelte';
	import Object from './Object.svelte';
	import ArrayLike from './ArrayLike.svelte';
	import ObjectRest from './ObjectRest.svelte';

	function run(component) {
		try {
			return render(component).body;
		} catch (e) {
			return e.name;
		}
	}
</script>

<p>Number: {@html run(Number)}</p>
<p>Object: {@html run(Object)}</p>
<p>ArrayLike: {@html run(ArrayLike)}</p>
<p>ObjectRest: {@html run(ObjectRest)}</p>
