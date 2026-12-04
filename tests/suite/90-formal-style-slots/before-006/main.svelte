<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section><Child>t{#each [1,2] as _}t{:else}t{/each}<b slot="x">t</b><span>t</span></Child><Child>{#if on}<section>t</section><div class="c">t</div>{/if}<b slot="x">t</b>{#each [1] as _}t{/each}</Child><Child><b slot="x">t</b><p>t</p></Child></section><div><span class="c">t</span></div><i class="probe"></i>

<style>
	.c ~ b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
