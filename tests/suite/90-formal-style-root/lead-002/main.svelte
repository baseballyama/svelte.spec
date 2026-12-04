<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}<p class="a">t</p>{/each}<Child><span class="a">t</span><p class="a" slot="x">t</p></Child><span>t</span><div><Child>t<i class="c" slot="x">t</i><p class="a">t</p><div class="c">t</div></Child><Child>{#if off}tt{/if}<b slot="x">t</b></Child></div><i class="probe"></i>

<style>
	:root + .c {
		border-top-style: dotted;
	}
	:root + div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
