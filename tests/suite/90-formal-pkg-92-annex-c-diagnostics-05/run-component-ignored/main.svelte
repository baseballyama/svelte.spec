<script>
	import Child from './Child.svelte';
	let n = $state(1);
	export function next() {
		n = 2;
	}
</script>

<!-- svelte-ignore a11y_missing_attribute -->
<Child a={n}><img title="c{n}"></Child>
<Child a="{n}" />
