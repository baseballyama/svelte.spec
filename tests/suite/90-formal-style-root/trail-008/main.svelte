<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}<p>t</p>{/each}<span>t</span><Child><section><Child>t<p class="c" slot="x">t</p><i class="a">t</i>t</Child><span class="a">t</span></section>t<b slot="x">t</b>{#if off}{#if off}<div>t</div>{/if}{:else}<section>t</section>{#if on}t{:else}<section class="a">t</section>t{/if}{/if}</Child>{#if on}<i class="a">t</i>{#each [] as _}{#each [1,2] as _}<section>t</section><i>t</i>{:else}<span>t</span>{/each}<section>t</section>{/each}{/if}<i class="probe"></i>

<style>
	section section ~ :root {
		border-top-style: dotted;
	}
	b > :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
