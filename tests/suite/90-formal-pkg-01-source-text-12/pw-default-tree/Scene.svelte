<script>
	import Child from './Child.svelte';
	let { v } = $props();
</script>  a  
	{v}  b <b>  c  {v} </b>  <i> </i>
{#if v}  <u> d</u>
  {/if}  <Child v={v}>  e  </Child> <pre>  f {v} </pre> <!--note-->  g 