<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section class="c">t{#if on}{#if on}tt{:else}tt{/if}<i class="a">t</i>{/if}</section><Child>{#each [1,2] as _}{#each [] as _}<p class="a">t</p>{/each}{/each}<b slot="x">t</b><span class="a">t</span><span class="c">t</span></Child><i class="probe"></i>

<style>
	:global(main) span + span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
