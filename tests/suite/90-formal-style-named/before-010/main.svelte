<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section class="c"><section><i class="c">t</i><div>t</div></section></section><Child>{#if off}<p class="a">t</p><span class="c">t</span>{:else}{#each [1,2] as _}t<span class="a">t</span>{:else}t{/each}<div>t<div class="c">t</div>t</div>{/if}<b slot="x">t</b><section class="a">t</section><span class="a">t</span></Child><span class="a">t</span><i class="probe"></i>

<style>
	.c ~ .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
