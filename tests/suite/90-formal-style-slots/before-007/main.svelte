<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b>{#each [1] as _}t<i class="a">t</i>{:else}{#each [] as _}tt{/each}{/each}</Child>{#if on}<span class="c">t</span>{/if}<Child>{#each [1,2] as _}<div class="a"><section>t</section><div class="a">t</div>t</div>{/each}<b slot="x">t</b>{#if off}t{/if}</Child><section>t</section><i class="probe"></i>

<style>
	b + .a {
		border-top-style: dotted;
	}
	.a + span + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
