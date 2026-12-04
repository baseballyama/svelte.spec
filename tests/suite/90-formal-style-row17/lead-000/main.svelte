<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [] as _}<div class="a">t</div>t{/each}{#each [1,2] as _}<section>t</section>{#if off}<i class="c">t</i>{:else}tt{/if}{:else}<section><div class="c">t</div></section>{/each}<div><i>t</i></div><i slot="x">t</i></Child><section><Child><section><p class="c">t</p><span class="c">t</span></section><b slot="x">t</b></Child>{#if on}<div class="a">tt<span class="c">t</span></div>{#each [] as _}t{:else}t{/each}{/if}</section>t<i>t</i><i class="probe"></i>

<style>
	b {
		> b {
			border-top-style: dotted;
		}
	}
	section {
		~ section {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
