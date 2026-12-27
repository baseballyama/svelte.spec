<script>
	import Child from './Child.svelte';
	let { v } = $props();
</script><div><pre>a{#snippet row(p)} 
 {p}  {/snippet}{@render row(v)}{#key v}
 k 
{/key}{#await v}{:then x}  {x}
{/await}<Child> 
 </Child><select> <option>o</option>
<option>p</option></select></pre></div>