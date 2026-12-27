<script>
	import Child from './Child.svelte';
	let { on, v, xs } = $props();
</script>
	<u>
 a	</u>{#if on} 
{v} x 
{:else} 
 <b> y</b> {/if}{#each xs as x} {x} , {:else}	 none {/each}{#key v}
 k{v}k
{/key}{#snippet row(p)} 
 r{p} {/snippet}{@render row(v)}<Child> 
 c{v}
 </Child><p>
 	</p><p> <!--n--> 
<!--m--> z <!--o-->
</p> {v} end 
