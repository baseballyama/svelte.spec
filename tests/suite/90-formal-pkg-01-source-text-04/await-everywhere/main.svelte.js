const a = await 1;
await a;
if (await a) {
	await 2;
}
export const { b } = await import('./other.js'), s = $state(await 1);
export default await a;
