<script>
	class C0 {
		first = $state.eager(2);
		second = $state((this.first + 1));
		constructor(x) {
			this.third = $state.eager((x + 1));
		}
	}
	let count = $state(3);
	let user = $state({ name: 'n' });
	let early = $state.eager((count * 2));
	let add = (x) => {
		return $state.eager((x + count));
	};
	let next = (_) => {
		return $state.eager((count = (count + 1)));
	};
	let box = new C0(6);
	count = ($state.eager(count) + 1);
	user.name = $state.eager((user.name + '1'));
</script>

<p title={$state.eager(user.name)} lang={$state.eager(null)}>{$state.eager(count)} {early} {add(10)}</p>
<p>{($state.eager(box.first) + $state.eager(box.second))} {$state.eager(box.third)} {$state.eager(next())} {$state.eager(count)}</p>
{#if $state.eager((count < 9))}<p>{$state.eager((count ? 'yes' : 'no'))}</p>
{:else}<p>else</p>
{/if}
