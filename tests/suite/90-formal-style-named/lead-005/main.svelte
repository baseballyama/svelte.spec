<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b>{#each [1,2] as _}<span class="a">t</span><i class="c">t</i>{/each}{#if off}<p class="c">t</p>{/if}</Child><span>t</span><section class="c"><span>t</span></section><i class="probe"></i>

<style>
	:global(main) .a ~ .c {
		border-top-style: dotted;
	}
	:global(main) span ~ .a + section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
