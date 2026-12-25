{let v = $state.raw(1)}
{const a = $inspect(v)}
{const b = $inspect(1).with(() => v)}
<button onclick={() => (v = 2)}>{v}</button>
