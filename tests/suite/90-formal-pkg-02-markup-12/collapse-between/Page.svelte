<script>
	import Child from './Child.svelte';
	let { on, v } = $props();
</script><p><b>a</b>
	  text 	
<u>b</u> 
 {#if on}x{/if}	<Child>c</Child>
{@render row()}  {#key v}k{/key}   
<b>d</b>

{v}  <b>e</b> <!--n--> <!--m--> tail</p>{#snippet row()}<s>r</s>		<s>s</s>{/snippet}