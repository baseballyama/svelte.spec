<script>
	import { i } from './x.js';
	const a = 1;
	function f(a) {
		a = 2;
		{
			let i = 1;
			i = 2;
		}
	}
</script>

{#each [1] as e, n}{#if e}{let e = $state(1)}{let n = $state(1)}<button onclick={() => { e = 2; n = 2; let a; a = 1; }}>x</button>
<input bind:value={e} />{/if}{/each}
{#snippet s(p)}{#if p}{let p = $state(1)}<input bind:value={p} />{/if}{/snippet}
