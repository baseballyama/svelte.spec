<script>
	import Child from './Child.svelte';
	let { v } = $props();
</script><svelte:options preserveWhitespace={false} />  a  
	{v}  b <b>  c  {v} </b>  <i> </i>
{#if v}  <u> d</u>
  {/if}  <Child v={v}>  e  </Child> <pre>  f {v} </pre> <!--note-->  g 