<script>
	import Opt from './Opt.svelte';

	let v = $state('b');
	let w = $state('c');
	let xs = $state(['a', 'b', 'c']);
	let yes = $state(true);
</script>

<select bind:value={v}><optgroup label="g"><option selected>a</option><option>b</option></optgroup>{#each xs as x}<option>{x}</option>{:else}{/each}{#if yes}<option value="b">if</option>{:else}{/if}{#key 0}<option value={v}>key</option>{/key}<Opt value={v} /><Opt value={w} />{@render opt(v)}{@render opt(w)}</select>
{#snippet opt(y)}<option value={y}>snippet</option>{/snippet}
<select bind:value={w}>{#each xs as x}<option value={x}>{x}</option>{:else}{/each}</select>
