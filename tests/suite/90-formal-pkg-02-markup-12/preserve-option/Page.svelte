<script>
	import Child from './Child.svelte';
	let { on, v, xs } = $props();
</script> 
<p> a 
<b> b </b>

<b>c</b> {v} {v}
</p>
{#if on} 
 <b>d</b>  {:else} e {/if} {#each xs as x}
{x} {/each}{#snippet row()} 
<s>r</s> {/snippet}{@render row()}<Child> 
 </Child><Child> f </Child><select> <option>g</option>
<option>h</option> </select><svg> <g></g>
<g></g> </svg><pre>
 i </pre>
