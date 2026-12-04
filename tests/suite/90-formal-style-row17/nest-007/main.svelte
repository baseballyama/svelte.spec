<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b class="a" slot="x">t</b><section class="a"><section class="c">t</section><div class="c">t</div></section></Child><Child>{#each [1,2] as _}<section><section class="c">t</section>t<div class="c">t</div></section><p class="c">t</p>{/each}<b slot="x">t</b>t</Child><Child>t{#each [1,2] as _}{#each [1] as _}<div class="a">t</div>t{:else}t{/each}{#each [1] as _}<span>t</span>{:else}<span class="a">t</span>{/each}{/each}<b class="a" slot="x">t</b>{#if on}<section class="a">t<section>t</section>t</section>{/if}</Child>{#each [] as _}<span>t</span>{/each}<i class="probe"></i>

<style>
	section {
		div {
			border-top-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
