<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

t{#each [1,2] as _}{#if on}<span>t</span>{#each [] as _}t<div class="a">t</div>{:else}t{/each}{/if}{/each}<Child><p class="a">t</p><b slot="x">t</b>{#if off}<span>t</span>{#if off}<p class="c">t</p><span class="a">t</span>{/if}{/if}</Child><i>t</i><i class="probe"></i>

<style>
	b + i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
