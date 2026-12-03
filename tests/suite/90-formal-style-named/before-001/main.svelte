<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i>t</i>{#if off}<span class="a">t</span>{:else}<div class="a">t</div>{/if}<Child><b slot="x">t</b>{#if off}<i class="a">t</i><span>t</span>{/if}{#if off}<p>t</p>{#if on}t<i class="c">t</i>{:else}<p class="c">t</p><span class="a">t</span>{/if}{/if}{#each [1,2] as _}<i class="c">t</i>{/each}</Child><Child><div>t</div><div class="c">t</div><b slot="x">t</b>{#each [1,2] as _}<section>t</section>{/each}</Child><i class="probe"></i>

<style>
	.c + section {
		border-top-style: dotted;
	}
	section + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
