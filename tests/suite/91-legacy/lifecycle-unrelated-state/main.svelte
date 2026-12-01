<script>
	import { beforeUpdate, afterUpdate } from 'svelte';
	let a = 0;
	let notState = 0;
	function bump() {
		notState++;
	}
	beforeUpdate(() => console.log('before'));
	afterUpdate(() => console.log('after'));
</script>

<button on:click={() => a++}>{a}</button>
<button on:click={bump}>other</button>
