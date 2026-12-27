<script>
	import Child from './Child.svelte';
	let { on, v, xs } = $props();
</script><pre> a  	<b> 
 b </b> 
<b>
</b>{#if on}
  {v} 
{:else} 
{/if} {#each xs as x} {x}
 {/each}<Child> 
 c {v} </Child>
</pre> 
 <p> d </p><textarea> t 

 u </textarea>