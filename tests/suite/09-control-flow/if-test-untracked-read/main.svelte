<script>
	import { untrack } from 'svelte';

	let a = $state(1);
	let b = $state(0);

	function check(name, value) {
		console.log(name);
		return value;
	}
</script>

<button onclick={() => (a = a ? 0 : '')}>a</button>
<button onclick={() => (b = 1)}>b</button>
<output>{#if a}A{:else if check('b', untrack(() => b))}B{:else}C{/if}</output>
