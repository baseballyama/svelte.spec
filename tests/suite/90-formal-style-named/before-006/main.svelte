<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b>{#each [1,2] as _}<section class="c"><div class="c">t</div></section>{/each}{#each [1,2] as _}{#if off}t{/if}{/each}<div class="a"><section>t</section><section class="c">t</section></div></Child>t<i class="probe"></i>

<style>
	.c + .c {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
