<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b>{#if on}<div class="a">t<p>t</p>t</div>{#each [1,2] as _}tt{:else}t{/each}{:else}{#if on}<span class="c">t</span>{/if}{#if on}t{:else}<p class="a">t</p><i>t</i>{/if}{/if}</Child><p class="c">t</p><Child><b slot="x">t</b><div><span class="c">t</span>t</div></Child><i class="probe"></i>

<style>
	div ~ p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
