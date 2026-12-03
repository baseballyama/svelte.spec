<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}{#each [1,2] as _}{#if on}<i>t</i>{/if}{:else}{#each [1,2] as _}t<span class="b">t</span>{/each}{/each}<span class="a">t</span>{/if}<div class="a"><section class="b"><Child><p>t</p><p class="b">t</p><span>t</span><b slot="x">t</b></Child><Child>t<p>t</p><b slot="x">t</b></Child></section><i class="b">t</i><Child>t<b slot="x">t</b></Child></div>t<section class="b">t</section><i class="probe"></i>

<style>
	p ~ span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
