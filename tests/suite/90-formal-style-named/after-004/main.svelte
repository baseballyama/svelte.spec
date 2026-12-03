<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1] as _}{#each [1,2] as _}<section>t</section><p class="c">t</p>{/each}{/each}<Child>{#if off}{#if on}t{/if}<p class="c">t</p>{/if}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	section ~ .c + div {
		border-top-style: dotted;
	}
	section + p + section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
