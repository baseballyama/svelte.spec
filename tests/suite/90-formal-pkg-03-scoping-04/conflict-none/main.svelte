<script>
	import { state, count } from './state.js';
	const derived = $derived(1);
	const other = $derived(2);
	$count(1);
	console.log($count, [$state], ...$state, $state.x, $state.f(1), { $state }, new $state(), `${$state}`, $state`x`, state, count);
	$effect(() => {});
</script>

<p title={$state}>{$state}{derived + other}</p>
{#if $state}{$count(2)}{/if}
