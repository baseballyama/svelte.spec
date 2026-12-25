{let v = $state.raw('a')}
{const { x = v } = {}}
{const { [v]: y } = {}}
{x}{y}
<button onclick={() => (v = 'b')}>{v}</button>
