<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div>{#each [1] as _}<section class="c">tt</section>{/each}<div class="c">t</div></div><Child><b slot="x">t</b>{#each [1,2] as _}<section>tt<i class="a">t</i></section>{/each}<div class="a">t</div></Child><Child><section class="a"><Child><b slot="x">t</b>t<i class="a">t</i>t</Child><Child>ttt<b slot="x">t</b></Child></section>{#each [] as _}{#each [] as _}t{/each}{#each [1] as _}t{/each}{:else}<div>t</div>{/each}<b slot="x">t</b></Child><Child>t{#each [1,2] as _}<div>t</div>{#each [] as _}tt{:else}t{/each}{:else}<span class="a">t</span>{/each}{#each [] as _}<span class="a">t</span><p class="c">t</p>{/each}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	div + b + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
