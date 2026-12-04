<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#if on}<i class="c">t</i><div>t</div>{:else}<section class="a">t</section>{/if}<b slot="x">t</b>{#if off}{#each [1,2] as _}t<span>t</span>{:else}t{/each}<p class="a">t</p>{/if}</Child><Child><div class="c">t</div><i slot="x">t</i></Child><p>t</p><i class="probe"></i>

<style>
	p {
		b {
			border-top-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
