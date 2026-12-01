<script>
	import { mount } from 'svelte';
	import Outer from './Outer.svelte';

	let el;
	let result = $state('');

	$effect(() => {
		try {
			mount(Outer, { target: el });
			result = 'mounted';
		} catch (e) {
			result = 'caught ' + e.message;
		}
	});
</script>

<div bind:this={el}></div>
<output>{result}</output>
