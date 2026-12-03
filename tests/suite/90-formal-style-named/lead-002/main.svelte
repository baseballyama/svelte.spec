<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [1,2] as _}<span>t</span>{:else}{#if off}t{/if}{/each}t<b slot="x">t</b></Child>{#if off}t{/if}<Child><b slot="x">t</b><p class="c">t</p>t</Child><i class="probe"></i>

<style>
	:global(main) span + span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
