<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b>t</Child><Child><p>t</p><i class="c" slot="x">t</i></Child><i class="a">t</i>{#if on}{#each [1] as _}<p class="a">t</p><span class="c">t</span>{:else}<i class="a">t</i>{/each}<section>t</section>{/if}<i class="probe"></i>

<style>
	.c {
		> .a {
			border-top-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
