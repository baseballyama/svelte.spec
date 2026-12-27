<script>
	let { v, xs } = $props();
</script><table><tbody>{#each xs as x (x)}<tr><td>{x}</td><td>s</td></tr>{/each}</tbody></table><select>{#each xs as x (x)}<option>{x}</option>{/each}</select><ul><li>a</li>{#if v}<li>b{v}</li>{/if}</ul><p>{v}</p><button>c{v}</button>{#key v}<b>k</b>{/key}