<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<p class="a">t</p>{:else}<section><p class="a">t</p><Child>tt<b slot="x">t</b>t</Child></section>{#each [1,2] as _}{#each [1] as _}<section class="a">t</section>t{/each}<span class="c">t</span>{/each}{/if}<span class="a">t</span><i class="probe"></i>

<style>
	b + span {
		border-top-style: dotted;
	}
	span ~ b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
