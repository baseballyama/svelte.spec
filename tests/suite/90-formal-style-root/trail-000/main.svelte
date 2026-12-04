<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><Child><p>t</p><div class="a"><section class="c">t</section><i class="a">t</i><Child>t<b slot="x">t</b></Child></div><p class="a" slot="x">t</p>{#if off}<p class="a">t</p>{#each [] as _}<div>t</div><section class="a">t</section>{/each}{:else}{#each [1] as _}<span>t</span>{:else}<span>t</span>{/each}t{/if}</Child>t<i class="probe"></i>

<style>
	.a .a > :root {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
