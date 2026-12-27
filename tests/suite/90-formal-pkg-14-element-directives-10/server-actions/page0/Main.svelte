<svelte:options runes />
<script>
	import { actions, fail, note } from '../lib.js';
</script>

<div use:actions.action_1={fail('parameter 1')} {@attach fail('attachment 1')} use:actions.action_1b title={note('title', "a\"b")} use:actions.action_2={fail('parameter 2')} {@attach fail('attachment 2')} use:actions.action_2b class:a={note('a', true)} style:color={note('color', "red")}><div use:actions.action_3={fail('parameter 3')} {@attach fail('attachment 3')} use:actions.action_3b>{note('text', "x<y")}</div></div><svelte:element this={note('tag', "section")} use:actions.action_4={fail('parameter 4')} {@attach fail('attachment 4')} use:actions.action_4b id={"i"}><b use:actions.action_5={fail('parameter 5')} {@attach fail('attachment 5')} use:actions.action_5b></b></svelte:element>{#each [1, 2] as x}<i use:actions.action_6={fail('parameter 6')} {@attach fail('attachment 6')} use:actions.action_6b>{x}</i>{/each}{#if note('test', 0)}<u use:actions.action_7={fail('parameter 7')} {@attach fail('attachment 7')} use:actions.action_7b></u>{:else}<s use:actions.action_8={fail('parameter 8')} {@attach fail('attachment 8')} use:actions.action_8b></s>{/if}
