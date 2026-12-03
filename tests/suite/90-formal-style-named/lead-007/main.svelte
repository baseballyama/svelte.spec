<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span class="c">t</span><section class="c">t</section><section>t<Child><div class="a"><i class="c">t</i></div><b slot="x">t</b>{#each [] as _}t{:else}<p class="a">t</p>{/each}</Child><Child><b slot="x">t</b>{#if off}t<section>t</section>{/if}</Child></section><i class="probe"></i>

<style>
	:global(body) span + .c + section {
		border-top-style: dotted;
	}
	:root .a + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
